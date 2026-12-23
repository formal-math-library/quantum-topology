/-
Involutions near their fixed points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic

/-!
# Involutions near fixed points

An involution of a manifold is determined near a fixed point by its derivative there, which is an
involution.  For a move of an oriented Riemannian orbifold the derivative is a rotation, so it fixes
a space of codimension at least two.

## Main results

* `FurtherProofs.Orbifold.eventually_eq_of_mfderiv_eq`: an involution whose derivative at a fixed
  point is the identity is the identity near this point.
* `FurtherProofs.Orbifold.MetricFrame.exists_rotation`: the derivative of a move is a rotation.
* `FurtherProofs.Orbifold.finrank_eqLocus_add_two_le`: the fixed vectors of a rotation.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The determinant of an involution. -/
theorem det_eq_neg_one_pow {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {D : V →ₗ[ℝ] V} (hD : ∀ v, D (D v) = v) :
    D.det = (-1) ^ finrank ℝ (V ⧸ LinearMap.eqLocus D LinearMap.id) := by
  set W := LinearMap.eqLocus D LinearMap.id
  have h : W ≤ W.comap D := fun v (hv : D v = v) => congrArg D hv
  have h1 : D.restrict h = LinearMap.id := LinearMap.ext fun v => Subtype.ext v.2
  have h2 : W.mapQ W D h = (-1 : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := W.mkQ_surjective v
    rw [LinearMap.smul_apply, neg_one_smul, eq_neg_iff_add_eq_zero]
    refine (Submodule.Quotient.mk_eq_zero W).2 (show D (D v + v) = D v + v from ?_)
    rw [map_add, hD, add_comm]
  rw [D.det_eq_det_mul_det W h, h1, h2, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id,
    one_mul, mul_one]

/-- A rotation of order two fixes a space of codimension at least two. -/
theorem finrank_eqLocus_add_two_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {a : V →ₗ[ℝ] V} (ha : ∀ v, a (a v) = v) (hdet : a.det = 1)
    (h : ∃ v, a v ≠ v) : finrank ℝ (LinearMap.eqLocus a LinearMap.id) + 2 ≤ finrank ℝ V := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.eqLocus a LinearMap.id)
  rw [det_eq_neg_one_pow ha] at hdet
  obtain ⟨c, hc⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).1 hdet
  obtain ⟨v, hv⟩ := h
  have h2 : finrank ℝ (V ⧸ LinearMap.eqLocus a LinearMap.id) ≠ 0 := fun h0 => by
    have h3 : LinearMap.eqLocus a LinearMap.id = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [← h1, h0, zero_add])
    exact hv (h3 ▸ Submodule.mem_top : v ∈ LinearMap.eqLocus a LinearMap.id)
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {σ : N → N} {y : N}

/-- The derivative of an involution at a fixed point is an involution. -/
theorem mfderiv_mfderiv_of_involution (hσ : ContMDiffAt I I ∞ σ y)
    (hσσ : ∀ᶠ z in 𝓝 y, σ (σ z) = z) (hy : σ y = y) (v : E) :
    (mfderiv I I σ y : E →L[ℝ] E) ((mfderiv I I σ y : E →L[ℝ] E) v) = v := by
  set D : E →L[ℝ] E := mfderiv I I σ y
  have h1 : HasMFDerivAt I I σ y D := (hσ.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt I I σ (σ y) D := by rwa [hy]
  have h3 := (h2.comp y h1).congr_of_eventuallyEq (f₁ := id) (hσσ.mono fun z hz => hz.symm)
  exact congrArg (fun L : E →L[ℝ] E => L v) (hasMFDerivAt_unique h3 (hasMFDerivAt_id y))

variable [FiniteDimensional ℝ E]

/-- An involution whose derivative at a fixed point is the identity is the identity near it. -/
theorem eventually_eq_of_mfderiv_eq [I.Boundaryless] [IsManifold I ∞ N]
    (hσ : ContMDiffAt I I ∞ σ y) (hσσ : ∀ᶠ z in 𝓝 y, σ (σ z) = z) (hy : σ y = y)
    (hD : (mfderiv I I σ y : E →L[ℝ] E) = .id ℝ E) : ∀ᶠ z in 𝓝 y, σ z = z := by
  set φ := extChartAt I y
  set g : E → E := fun e => φ (σ (φ.symm e)) with hg
  have hg' : writtenInExtChartAt I I y σ = g := by
    rw [writtenInExtChartAt, hy]
    rfl
  have h1 : ContDiffAt ℝ ∞ g (φ y) := by
    have h := (contMDiffAt_iff.1 hσ).2
    rwa [I.range_eq_univ, contDiffWithinAt_univ, hy] at h
  have h2 : HasFDerivAt g (.id ℝ E) (φ y) := by
    have h := (hσ.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [hg', I.range_eq_univ] at h
    exact hD ▸ hasFDerivWithinAt_univ.1 h
  -- the sum of a point and its image determines the point
  set L : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have h3 : HasStrictFDerivAt (fun e => e + g e) L.toContinuousLinearMap (φ y) := by
    refine ((hasStrictFDerivAt_id (φ y)).add (h1.hasStrictFDerivAt' h2 (by simp))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun e => (two_smul ℝ e).symm
  have h4 := h3.mem_toOpenPartialHomeomorph_source
  set P := h3.toOpenPartialHomeomorph fun e => e + g e
  have h5 : ∀ᶠ z in 𝓝 y, φ z ∈ P.source :=
    (continuousAt_extChartAt (I := I) y).eventually (P.open_source.mem_nhds h4)
  have h6 : Filter.Tendsto σ (𝓝 y) (𝓝 y) := by
    have h := hσ.continuousAt.tendsto
    rwa [hy] at h
  have h7 : φ.source ∈ 𝓝 y := extChartAt_source_mem_nhds y
  filter_upwards [h5, h6.eventually h5, h7, h6.eventually h7, hσσ] with z hz hz' hzs hzs' hzz
  refine φ.injOn hzs' hzs (P.injOn hz' hz ?_)
  show φ (σ z) + g (φ (σ z)) = φ z + g (φ z)
  simp only [hg, φ.left_inv hzs, φ.left_inv hzs', hzz]
  exact add_comm _ _

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]

/-- In the gauge at a fixed point the derivative of a move is a rotation. -/
theorem MetricFrame.exists_rotation {n : ℕ} (T : MetricFrame I X n) {m : Move I X} {y : Cover I X}
    (hm : y ∈ (move m).source) (hy : move m y = y) :
    ∃ (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n))
      (a : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ v : E, a (L v) = L ((mfderiv I I (move m) y : E →L[ℝ] E) v)) ∧ a.toLinearMap.det = 1 := by
  have hk := T.cover.mem_source_index y
  set k := T.cover.index y
  set D : E →L[ℝ] E := mfderiv I I (move m) y
  set b : Basis (Fin n) ℝ E := (T.cover.isLocalFrameOn_gauge k).toBasisAt hk
  have hb (i : Fin n) : b i = T.cover.gauge k i y :=
    (T.cover.isLocalFrameOn_gauge k).toBasisAt_coe hk i
  set R := T.cover.change (T.carry m k) k y
  have hD (i : Fin n) : D (b i) = ∑ j, R i j • b j := by
    have h := T.mfderiv_gauge i hm hk
    rw [hy, T.cover.gauge_eq_sum_change (T.carry m k) k] at h
    simp only [hb]
    exact h
  have hR := Matrix.mem_specialOrthogonalGroup_iff.1 (T.cover.change_mem (T.carry m k) k y)
  set c := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  set L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (b.equiv c (.refl _)).toContinuousLinearEquiv
  have hL (i : Fin n) : L (b i) = c i := b.equiv_apply i c (.refl _)
  set a := (InstantonKnot.rotateForm (V := ℝ) R.transpose (by
    rw [Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).1 hR.1)).toLinearIsometry
  have ha (i : Fin n) : a (c i) = ∑ j, R i j • c j := by
    ext j
    simp [a, c, InstantonKnot.rotateForm_apply, Pi.single_apply]
  refine ⟨L, a, fun v => ?_, ?_⟩
  · refine LinearMap.congr_fun (f := a.toLinearMap ∘ₗ L.toLinearMap)
      (g := L.toLinearMap ∘ₗ D.toLinearMap) (b.ext fun i => ?_) v
    change a (L (b i)) = L (D (b i))
    rw [hL, ha, hD, map_sum]
    simp only [map_smul, hL]
  · have h : LinearMap.toMatrix c c a.toLinearMap = R.transpose := by
      ext i j
      simp [LinearMap.toMatrix_apply, ha, Finsupp.single_apply]
    rw [← LinearMap.det_toMatrix c, h, Matrix.det_transpose, hR.2]

end FurtherProofs.Orbifold
