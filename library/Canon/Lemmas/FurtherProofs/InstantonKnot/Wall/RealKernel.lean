/-
The harmonic one-forms on the product of a surface and a plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.RealForms

/-!
# The harmonic one-forms

On the product of a surface of positive curvature and a flat plane, a one-form of class `L²_1` is
orthogonal to the harmonic ones if its last two components have the mean zero.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane.mem_orthogonal_ker`: the forms
  orthogonal to the harmonic ones.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane.index_formDeformation`: the index.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FurtherProofs.InstantonKnot.MetricBundle

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane

/-- The vectors which are orthogonal to two given ones. -/
private theorem finrank_quotient_eq_two {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {u v : X} (hu : ⟪u, u⟫ ≠ 0) (hv : ⟪v, v⟫ ≠ 0) (h : ⟪u, v⟫ = 0) {S : Submodule ℝ X}
    (hS : ∀ x, x ∈ S ↔ ⟪u, x⟫ = 0 ∧ ⟪v, x⟫ = 0) : finrank ℝ (X ⧸ S) = 2 := by
  obtain rfl : S = ((innerₛₗ ℝ u).prod (innerₛₗ ℝ v)).ker :=
    Submodule.ext fun x => (hS x).trans
      (Prod.ext_iff (x := (⟪u, x⟫, ⟪v, x⟫)) (y := (0, 0))).symm
  refine (LinearMap.quotKerEquivOfSurjective _ fun p =>
    ⟨(p.1 / ⟪u, u⟫) • u + (p.2 / ⟪v, v⟫) • v, Prod.ext ?_ ?_⟩).finrank_eq.trans (by simp)
  · show ⟪u, _⟫ = p.1
    rw [inner_add_right, inner_smul_right, inner_smul_right, h, mul_zero, add_zero,
      div_mul_cancel₀ _ hu]
  · show ⟪v, _⟫ = p.2
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm u v, h, mul_zero,
      zero_add, div_mul_cancel₀ _ hv]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {κ : ℝ} (hT : T.IsSurfaceTimesPlane κ)
include hT

/-- The last two forms of the frame are harmonic. -/
private theorem exists_harmonic {j : Fin 4} (hj : 2 ≤ j) : ∃ K ∈ (trivial T ℝ).formDeformation.ker,
    (trivial T ℝ).forms.jetValue K =ᵐ[T.volume] (fun _ => EuclideanSpace.single j 1) ∧
      ∀ J, ⟪K, J⟫ = ∫ x, (trivial T ℝ).forms.jetValue J x j ∂T.volume := by
  set L := (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) j).toContinuousLinearMap
  have hL : IsParallel (trivial T ℝ).forms (trivial T ℝ) L.toLinearMap :=
    hT.isParallel_forms_proj _ hj
  obtain ⟨hw, h0⟩ := hL.adjoint.mem_parallelSections (w := fun _ => 1)
    ⟨isSmooth_trivial.2 contMDiff_const, funext fun x => PiLp.ext fun i =>
      (deriv_trivial i _ x).trans (frameDeriv_fun_const ..)⟩
  obtain ⟨K, hK⟩ := hw.exists_isJet (.of_compactSpace _)
  have h1 : K.1.snd = 0 := Lp.ext (hK.snd_ae_eq.trans (by
    rw [h0]
    exact (Lp.coeFn_zero _ _ _).symm))
  have h2 : (trivial T ℝ).forms.jetGradient K = 0 := h1
  refine ⟨K, ?_, ?_, fun J => ?_⟩
  · show (trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0 K = 0
    simp [diracOperator, h2]
  · refine hK.fst_ae_eq.trans (.of_forall fun x => ext_inner_right ℝ fun v => ?_)
    refine (ContinuousLinearMap.adjoint_inner_left L _ _).trans ?_
    refine Eq.trans ?_ (EuclideanSpace.inner_single_left j (1 : ℝ) v).symm
    simp [L]
  · have h3 : ⟪K, J⟫ = ⟪K.1.fst, J.1.fst⟫ + ⟪K.1.snd, J.1.snd⟫ := WithLp.prod_inner_apply K.1 J.1
    rw [h3, h1, inner_zero_left, add_zero, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hK.fst_ae_eq] with x hx
    rw [hx]
    exact (ContinuousLinearMap.adjoint_inner_left L _ _).trans (by simp [L]; rfl)

variable [ConnectedSpace M]

/-- **The one-forms orthogonal to the harmonic ones.** -/
theorem mem_orthogonal_ker (hκ : 0 < κ) {J : (trivial T ℝ).forms.jets} :
    J ∈ (trivial T ℝ).formDeformation.kerᗮ ↔
      ∀ j : Fin 4, 2 ≤ j → ∫ x, (trivial T ℝ).forms.jetValue J x j ∂T.volume = 0 := by
  have h1 {J : (trivial T ℝ).forms.jets} (hJ : J ∈ (trivial T ℝ).formDeformation.kerᗮ) (j : Fin 4)
      (hj : 2 ≤ j) : ∫ x, (trivial T ℝ).forms.jetValue J x j ∂T.volume = 0 := by
    obtain ⟨K, hK, -, h⟩ := hT.exists_harmonic hj
    exact (h J).symm.trans (hJ K hK)
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨C, hC0, hC⟩ := T.exists_norm_sq_le_jetGradient
  have : CompleteSpace (trivial T ℝ).formDeformation.ker :=
    (trivial T ℝ).formDeformation.isClosed_ker.completeSpace_coe
  obtain ⟨p, hp, q, hq, rfl⟩ :=
    (trivial T ℝ).formDeformation.ker.exists_add_mem_mem_orthogonal J
  have h2 {j : Fin 4} (hj : 2 ≤ j) : ∫ x, (trivial T ℝ).forms.jetValue p x j ∂T.volume = 0 := by
    obtain ⟨K, hK, -, h'⟩ := hT.exists_harmonic hj
    have h3 := (h' _).trans (h j hj)
    rwa [inner_add_right, hq K hK, add_zero, h'] at h3
  have h3 := hT.norm_sq_le_formDeformation hκ hC0 hC (h2 le_rfl) (h2 (by decide))
  rw [show (trivial T ℝ).formDeformation p = 0 from hp, norm_zero, zero_pow two_ne_zero, mul_zero,
    sq_nonpos_iff, norm_eq_zero] at h3
  rwa [h3, zero_add]

/-- **The index of the operator** on real forms. -/
theorem index_formDeformation (hκ : 0 < κ) :
    (trivial T ℝ).formDeformation.toLinearMap.index = 0 := by
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  obtain ⟨K, hK, hK1, hK2⟩ := hT.exists_harmonic (j := 2) le_rfl
  obtain ⟨K', hK', hK1', hK2'⟩ := hT.exists_harmonic (j := 3) (by decide)
  set D := (trivial T ℝ).formDeformation
  let e (j : Fin 4) := Lp.const 2 T.volume (EuclideanSpace.single j (1 : ℝ))
  have hec (j : Fin 4) : e j =ᵐ[T.volume] fun _ => EuclideanSpace.single j 1 :=
    Lp.coeFn_const 2 T.volume _
  have he (j : Fin 4) (v : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume) :
      ⟪e j, v⟫ = ∫ x, v x j ∂T.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hec j] with x hx
    rw [hx]
    exact (EuclideanSpace.inner_single_left j (1 : ℝ) (v x)).trans (by simp)
  have hi {f : M → PiLp 2 fun _ : Fin 4 => ℝ} {i : Fin 4}
      (hf : f =ᵐ[T.volume] fun _ => EuclideanSpace.single i 1) (j : Fin 4) :
      ∫ x, f x j ∂T.volume = if j = i then T.volume.real univ else 0 := by
    rw [integral_congr_ae (hf.mono fun x hx => congrArg (fun a : PiLp 2 _ => a j) hx)]
    simp [PiLp.single_apply]
  have hv : T.volume.real univ ≠ 0 := measureReal_univ_pos.ne'
  have h1 : finrank ℝ (_ ⧸ D.kerᗮ) = 2 := by
    refine finrank_quotient_eq_two (u := K) (v := K') (by rwa [hK2, hi hK1, if_pos rfl])
      (by rwa [hK2', hi hK1', if_pos rfl]) (by rw [hK2, hi hK1', if_neg (by decide)]) fun J => ?_
    refine (hT.mem_orthogonal_ker hκ).trans ⟨fun h => ⟨?_, ?_⟩, fun h j hj => ?_⟩
    · exact (hK2 J).trans (h 2 le_rfl)
    · exact (hK2' J).trans (h 3 (by decide))
    · obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
      · exact (hK2 J).symm.trans h.1
      · exact (hK2' J).symm.trans h.2
  have h2 : finrank ℝ (_ ⧸ D.range) = 2 := by
    refine finrank_quotient_eq_two (u := e 0) (v := e 1) (by rwa [he, hi (hec 0), if_pos rfl])
      (by rwa [he, hi (hec 1), if_pos rfl]) (by rw [he, hi (hec 1), if_neg (by decide)]) fun v => ?_
    rw [he, he]
    exact hT.mem_range_formDeformation hκ v
  have : CompleteSpace D.ker := D.isClosed_ker.completeSpace_coe
  have h5 := (Submodule.quotientEquivOfIsCompl _ _ D.ker.isCompl_orthogonal.symm).finrank_eq
  rw [LinearMap.index, ← h5, h1]
  exact sub_eq_zero.2 (congrArg Nat.cast h2.symm)

end FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane
