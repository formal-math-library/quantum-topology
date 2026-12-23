/-
The orientation of a branched cover which is given by square roots.
-/
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.Manifold.Orientation.OfForm
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.DenseOrientation
import Mathlib.RingTheory.Complex

/-!
# Orientations of branched covers

Let `p : N → M` be a map of manifolds of the same dimension which is a local diffeomorphism on a
dense set, and which is near each of the other points the projection of a square root of a complex
function with a simple zero.  There it is a square in one complex coordinate.  Therefore an
orientation of `M` gives one of `N`.

## Main result

* `FurtherProofs.Orbifold.exists_preservesAt_of_sq`: the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ E K} {M : Type*} [TopologicalSpace M]
  [ChartedSpace K M] {p : N → M} {r : N → ℂ} {f : M → ℂ} {x : N}

/-- The differential of a square root. -/
theorem mvfderiv_eq_of_sq {y : N} (hp : MDifferentiableAt I J p y)
    (hr : MDifferentiableAt I 𝓘(ℝ, ℂ) r y) (hf : MDifferentiableAt J 𝓘(ℝ, ℂ) f (p y))
    (h : ∀ᶠ z in 𝓝 y, r z ^ 2 = f (p z)) (v : TangentSpace I y) :
    mvfderiv J f (p y) (mfderiv I J p y v) = 2 * r y * mvfderiv I r y v := by
  have h1 := ((hasDerivAt_pow 2 (r y)).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp y
    hr.hasMFDerivAt
  have h2 := (hf.hasMFDerivAt.comp y hp.hasMFDerivAt).congr_of_eventuallyEq (f₁ := (· ^ 2) ∘ r) h
  refine (congrArg (fun L : E →L[ℝ] ℂ => L v) (hasMFDerivAt_unique h2 h1)).trans ?_
  show mvfderiv I r y v * (((2 : ℕ) : ℂ) * r y ^ (2 - 1)) = _
  simp [mul_comm]

variable [FiniteDimensional ℝ E] [IsManifold J 1 M]

omit [FiniteDimensional ℝ E] in
/-- The differential of a map to a manifold, in a chart. -/
private theorem hasMFDerivAt_extChartAt_comp {x : M} {y : N} (hp : MDifferentiableAt I J p y)
    (hy : p y ∈ (chartAt K x).source) : HasMFDerivAt I 𝓘(ℝ, E) (fun z => extChartAt J x (p z)) y
      ((tangentCoordChange J (p y) x (p y)).comp (mfderiv I J p y : E →L[ℝ] E)) := by
  have h1 := (mdifferentiableAt_extChartAt (I := J) hy).hasMFDerivAt
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy] at h1
  exact h1.comp y hp.hasMFDerivAt

/-- Near a zero of a square root the map `p` differs from a local diffeomorphism by maps of positive
determinant. -/
private theorem exists_chart_of_sq (hp : ∀ᶠ y in 𝓝 x, ContMDiffAt I J 1 p y)
    (hr : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) 1 r y)
    (hf : ∀ᶠ z in 𝓝 (p x), ContMDiffAt J 𝓘(ℝ, ℂ) 1 f z) (hsq : ∀ᶠ y in 𝓝 x, r y ^ 2 = f (p y))
    (hs : Surjective (mvfderiv J f (p x)))
    (hv : ∀ v : TangentSpace I x, mfderiv I J p x v = 0 → mvfderiv I r x v = 0 → v = 0)
    (h0 : r x = 0) : ∃ k : N → E, ContMDiffAt I 𝓘(ℝ, E) 1 k x ∧ Injective (mvfderiv I k x) ∧
      ∀ᶠ y in 𝓝 x, r y ≠ 0 → ∃ B : E →L[ℝ] E, 0 < LinearMap.det (B : E →ₗ[ℝ] E) ∧
        ∀ v, mvfderiv I k y v =
          B (tangentCoordChange J (p y) (p x) (p y) (mfderiv I J p y v)) := by
  have hpc : ContinuousAt p x := hp.self_of_nhds.continuousAt
  let P (y : N) : E →L[ℝ] ℂ := (mvfderiv J f (p y)).comp (tangentCoordChange J (p x) (p y) (p y))
  let Q (y : N) : E →L[ℝ] E :=
    (tangentCoordChange J (p y) (p x) (p y)).comp (mfderiv I J p y : E →L[ℝ] E)
  let D (y : N) : E →L[ℝ] ℂ := mvfderiv I r y
  have hP : ContinuousAt P x :=
    (continuousAt_mvfderiv_comp_tangentCoordChange hf.self_of_nhds).comp hpc
  have hself (w : E) : tangentCoordChange J (p x) (p x) (p x) w = w :=
    tangentCoordChange_self (mem_extChartAt_source (p x))
  have hs' : Surjective (P x) := fun z => (hs z).imp fun w hw =>
    (congrArg (mvfderiv J f (p x)) (hself w)).trans hw
  obtain ⟨S₀, hS₀⟩ := (P x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hs')
  let S : ℂ →L[ℝ] E := S₀.toContinuousLinearMap
  have hS (z : ℂ) : P x (S z) = z := congrArg (fun L : ℂ →ₗ[ℝ] ℂ => L z) hS₀
  have hx : ∀ᶠ y in 𝓝 x, p y ∈ (chartAt K (p x)).source ∧ MDifferentiableAt I J p y ∧
      MDifferentiableAt I 𝓘(ℝ, ℂ) r y ∧ ∀ v : E, P y (Q y v) = 2 * r y * D y v := by
    filter_upwards [hpc.eventually (chart_source_mem_nhds K (p x)), hp, hr, hpc.eventually hf,
      hsq.eventually_nhds] with y hy h2 h3 h4 h5
    refine ⟨hy, h2.mdifferentiableAt one_ne_zero, h3.mdifferentiableAt one_ne_zero, fun v => ?_⟩
    have h1 : tangentCoordChange J (p x) (p y) (p y) (Q y v) = (mfderiv I J p y : E →L[ℝ] E) v :=
      (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, by rwa [extChartAt_source]⟩,
        mem_extChartAt_source _⟩).trans (tangentCoordChange_self (mem_extChartAt_source (p y)))
    exact (congrArg (mvfderiv J f (p y)) h1).trans (mvfderiv_eq_of_sq
      (h2.mdifferentiableAt one_ne_zero) (h3.mdifferentiableAt one_ne_zero)
        (h4.mdifferentiableAt one_ne_zero) h5 v)
  have hk (y : N) (hy : p y ∈ (chartAt K (p x)).source) (hpy : MDifferentiableAt I J p y)
      (hry : MDifferentiableAt I 𝓘(ℝ, ℂ) r y) : mvfderiv I
        (fun y => extChartAt J (p x) (p y) + S (r y)) y = Q y + S.comp (D y) :=
    ((hasMFDerivAt_extChartAt_comp hpy hy).add (S.hasMFDerivAt.comp y hry.hasMFDerivAt)).mfderiv
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx.self_of_nhds
  refine ⟨fun y => extChartAt J (p x) (p y) + S (r y), ?_, ?_, ?_⟩
  · exact ((contMDiffAt_extChartAt (x := p x)).comp x hp.self_of_nhds).add
      (S.contMDiff.contMDiffAt.comp x hr.self_of_nhds)
  · rw [hk x hx1 hx2 hx3]
    refine (injective_iff_map_eq_zero _).2 fun (v : E) hv' => ?_
    have h1 : Q x v + S (D x v) = 0 := hv'
    have h2 := congrArg (P x) h1
    rw [map_add, hS, hx4, h0, mul_zero, zero_mul, zero_add, map_zero] at h2
    rw [h2, map_zero, add_zero] at h1
    exact hv v ((hself _).symm.trans h1) h2
  · let A (y : N) : ℂ →L[ℝ] ℂ := (2 * r y) • .id ℝ ℂ + (P y).comp S
    have hA : ∀ᶠ y in 𝓝 x, 0 < (A y).det := by
      have h1 : ContinuousAt A x := ((continuousAt_const.mul
        hr.self_of_nhds.continuousAt).smul continuousAt_const).add
          (hP.clm_comp continuousAt_const)
      have h2 : A x = .id ℝ ℂ := ContinuousLinearMap.ext fun z => by simp [A, h0, hS]
      refine (ContinuousLinearMap.continuous_det.continuousAt.comp h1).eventually (lt_mem_nhds ?_)
      simp [h2, ContinuousLinearMap.det]
    filter_upwards [hx, hA] with y ⟨hy, hpy, hry, hD⟩ hy' h1
    let c : ℂ →L[ℝ] ℂ := (2 * r y)⁻¹ • .id ℝ ℂ
    refine ⟨.id ℝ E + S.comp (c.comp (P y)), ?_, fun (v : E) => ?_⟩
    · have h2 : LinearMap.id + (c.comp (P y) : E →ₗ[ℝ] ℂ) ∘ₗ (S : ℂ →ₗ[ℝ] E) =
          (c : ℂ →ₗ[ℝ] ℂ) ∘ₗ (A y : ℂ →ₗ[ℝ] ℂ) := LinearMap.ext fun z => by
        show z + (2 * r y)⁻¹ * P y (S z) = (2 * r y)⁻¹ * (2 * r y * z + P y (S z))
        field_simp
      have h3 : LinearMap.det (c : ℂ →ₗ[ℝ] ℂ) = Complex.normSq (2 * r y)⁻¹ :=
        Algebra.norm_complex_apply _
      have h4 := AngularForm.det_one_add_comp_comm (S : ℂ →ₗ[ℝ] E) (c.comp (P y) : E →ₗ[ℝ] ℂ)
      rw [h2, LinearMap.det_comp, h3] at h4
      refine lt_of_lt_of_eq (mul_pos ?_ hy') h4.symm
      rw [Complex.normSq_pos]
      simpa using h1
    · rw [hk y hy hpy hry]
      have h2 : D y v = c (P y (Q y v)) := by
        rw [hD]
        show D y v = (2 * r y)⁻¹ * (2 * r y * D y v)
        field_simp
      exact congrArg (fun z => Q y v + S z) h2

/-- **The orientation of a branched cover.** -/
theorem exists_preservesAt_of_sq [IsManifold I 1 N] (o : Manifold.Orientation J M)
    (hp : ContMDiff I J 1 p) {R : Set N} (hR : Dense R) (hb : ∀ y ∈ R, Injective (mfderiv I J p y))
    (h : ∀ x ∉ R, ∃ (r : N → ℂ) (f : M → ℂ), (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) 1 r y) ∧
      (∀ᶠ z in 𝓝 (p x), ContMDiffAt J 𝓘(ℝ, ℂ) 1 f z) ∧ (∀ᶠ y in 𝓝 x, r y ^ 2 = f (p y)) ∧
      Surjective (mvfderiv J f (p x)) ∧
      (∀ v : TangentSpace I x, mfderiv I J p x v = 0 → mvfderiv I r x v = 0 → v = 0) ∧ r x = 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ R → r y ≠ 0) :
    ∃ o' : Manifold.Orientation I N, ∀ y ∈ R, o'.PreservesAt o p y := by
  let σ (z : M) : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun z
  let D (y : N) : E →L[ℝ] E := mfderiv I J p y
  have h1 (y : N) : ∃ w, y ∈ R → CarriesOrientation w (σ (p y)) (D y) := by
    by_cases hy : y ∈ R
    · exact (exists_carriesOrientation_to (σ (p y)) ⟨hb y hy, LinearMap.injective_iff_surjective
        (f := (D y).toLinearMap).1 (hb y hy)⟩).imp fun w hw _ => hw
    · exact ⟨σ (p y), fun h => absurd h hy⟩
  choose θ hθ using h1
  suffices h2 : ∀ x, ∃ w, ∀ᶠ y in 𝓝 x, y ∈ R →
      CarriesOrientation w (θ y) (tangentCoordChange I x y y) by
    obtain ⟨o', ho'⟩ := Orientation.exists_of_dense hR h2
    refine ⟨o', fun y hy => ?_⟩
    rw [Orientation.preservesAt_iff_carriesOrientation, ho' y hy]
    exact hθ y hy
  intro x
  have h2 : ∃ k : N → E, ContMDiffAt I 𝓘(ℝ, E) 1 k x ∧ Injective (mvfderiv I k x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ R → ∃ B : E →L[ℝ] E, 0 < LinearMap.det (B : E →ₗ[ℝ] E) ∧
        ∀ v, mvfderiv I k y v =
          B (tangentCoordChange J (p y) (p x) (p y) (mfderiv I J p y v)) := by
    by_cases hx : x ∈ R
    · have h3 (y : N) (hy : p y ∈ (chartAt K (p x)).source) (v : TangentSpace I y) :
          mvfderiv I (fun y => extChartAt J (p x) (p y)) y v =
            tangentCoordChange J (p y) (p x) (p y) (mfderiv I J p y v) :=
        congrArg (fun L : E →L[ℝ] E => L v)
          (hasMFDerivAt_extChartAt_comp ((hp y).mdifferentiableAt one_ne_zero) hy).mfderiv
      refine ⟨fun y => extChartAt J (p x) (p y), (contMDiffAt_extChartAt (x := p x)).comp x (hp x),
        (injective_iff_map_eq_zero _).2 fun v hv => (injective_iff_map_eq_zero _).1 (hb x hx) v ?_,
        ?_⟩
      · exact (tangentCoordChange_self (v := D x v) (mem_extChartAt_source (p x))).symm.trans
          ((h3 x (mem_chart_source K (p x)) v).symm.trans hv)
      · exact (hp.continuous.continuousAt.eventually (chart_source_mem_nhds K (p x))).mono
          fun y hy _ => ⟨.id ℝ E, by simp, h3 y hy⟩
    · obtain ⟨r, f, hr, hf, hsq, hs, hv, h0, h5⟩ := h x hx
      obtain ⟨k, h6, h7, h8⟩ := exists_chart_of_sq (.of_forall hp) hr hf hsq hs hv h0
      exact ⟨k, h6, h7, (h8.and h5).mono fun y hy hyR => hy.1 (hy.2 hyR)⟩
  obtain ⟨k, hk, hk', hB⟩ := h2
  let K (y : N) : E →L[ℝ] E := mvfderiv I k y
  obtain ⟨w, hw⟩ := exists_carriesOrientation_to (L := K x) (σ (p x))
    ⟨hk', LinearMap.injective_iff_surjective (f := (K x).toLinearMap).1 hk'⟩
  have h3 : ∀ᶠ y in 𝓝 x, CarriesOrientation w (σ (p x))
      ((K y).comp (tangentCoordChange I x y y)) := by
    have h4 : ContinuousAt (fun y => (K y).comp (tangentCoordChange I x y y)) x :=
      continuousAt_mvfderiv_comp_tangentCoordChange hk
    have h5 : (K x).comp (tangentCoordChange I x x x) = K x := ContinuousLinearMap.ext fun v =>
      congrArg (K x) (tangentCoordChange_self (mem_extChartAt_source x))
    rw [ContinuousAt, h5] at h4
    exact h4.eventually hw.eventually
  refine ⟨w, ?_⟩
  filter_upwards [hB, h3, hp.continuous.continuousAt.eventually (o.locally_const (p x))]
    with y h4 h5 ⟨A, hA, hA'⟩ hy
  obtain ⟨B, hB, h6⟩ := h4 hy
  refine carriesOrientation_of_comp ?_ h5
  have h7 : K y = B.comp ((tangentCoordChange J (p y) (p x) (p y)).comp (D y)) :=
    ContinuousLinearMap.ext h6
  rw [h7]
  refine CarriesOrientation.comp (w' := σ (p x)) ?_ (CarriesOrientation.comp
    (w' := σ (p y)) ⟨A, hA, (Orientation.reindex_finCongr_self _ _).trans hA'⟩ (hθ y hy))
  classical
  rw [carriesOrientation_iff_sign_det (σ (p x))]
  simp [sign_pos hB]

end FurtherProofs.Orbifold
