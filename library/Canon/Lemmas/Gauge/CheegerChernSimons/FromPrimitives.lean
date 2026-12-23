/-
Flat connections for `SL(n, ℂ)` from local primitives, on manifolds with boundary.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.Gauge
import Canon.Lemmas.Gauge.CheegerChernSimons.Primitive
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flat connections from local primitives

Where a connection has a primitive `h` it is the product of the globally smooth functions `h⁻¹`
and `dh`, cut off, so its curvature vanishes; no boundary condition enters.  Conversely, smooth
functions of determinant one on the sets of an open cover, with locally constant quotients, are
primitives of one flat connection for `SL(n, ℂ)`.

## Main results

* `Gauge.isFlat_of_forall_exists_isUnitPrimitiveOn`: a connection with primitives is flat.
* `Gauge.exists_connection_of_unitPrimitives`: the connection of a family of primitives.
-/

open scoped Manifold ContDiff Topology
open Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- A function that is smooth at the points of an open set agrees, near each of its points, with
a smooth function on the manifold. -/
theorem exists_contMDiff_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set M} (hU : IsOpen U) {f : M → F} (hf : ∀ y ∈ U, ContMDiffAt I 𝓘(ℝ, F) ∞ f y) {x : M}
    (hx : x ∈ U) : ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, -, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (hU.mem_nhds hx)
  refine ⟨fun y => χ y • f y, fun y => ?_, ?_⟩
  · by_cases hy : y ∈ tsupport χ
    · exact χ.contMDiff.contMDiffAt.smul (hf y (hχU hy))
    · refine (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [hz]
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]

variable [CompleteSpace 𝔸] {G : Submonoid 𝔸} {A : Connection I M G} {U : Set M} {h : M → 𝔸ˣ}

/-- The curvature vanishes where there is a primitive. -/
theorem IsUnitPrimitiveOn.curvature_eq_zero (hh : IsUnitPrimitiveOn A U h) (hU : IsOpen U) {x : M}
    (hx : x ∈ U) : A.curvature x = 0 := by
  obtain ⟨f, hf, hfh⟩ := exists_contMDiff_eventuallyEq hU hh.contMDiffAt hx
  obtain ⟨g, hg, hgh⟩ := exists_contMDiff_eventuallyEq hU
    (fun y hy => (hh.inv_spec hy).1) hx
  set df := Manifold.extDeriv I fun y =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y) with hdf
  have hdfs : Manifold.IsSmoothForm I df :=
    ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2 hf).extDeriv
  have hdfv : ∀ y v, df y ![v] =
      NormedSpace.fromTangentSpace (f y) (mfderiv I 𝓘(ℝ, 𝔸) f y v) := fun y v =>
    Manifold.extDeriv_constOfIsEmpty_apply f y (hf.mdifferentiableAt (by simp)) v
  have hA : ∀ᶠ y in 𝓝 x, A.toFun y =
      ((ContinuousLinearMap.mul ℝ 𝔸) (g y)).compContinuousAlternatingMap (df y) := by
    filter_upwards [hU.mem_nhds hx, hfh.eventuallyEq_nhds, hgh] with y hy hyf hyg
    refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
    show A y ![v] = g y * df y ![v]
    rw [hdfv, hyf.mfderiv_eq, hyg]
    refine Eq.symm ((congrArg (((h y)⁻¹ : 𝔸ˣ).1 * ·) (hh.deriv_eq y hy v)).trans ?_)
    exact Units.inv_mul_cancel_left _ _
  refine ContinuousAlternatingMap.ext_fin_two fun u v => ?_
  have hrem : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] ∧
      Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    constructor <;> (funext j; fin_cases j; rfl)
  have hd : Manifold.extDeriv I A.toFun x ![u, v] =
      NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x u) * df x ![v] -
        NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v) * df x ![u] := by
    rw [Manifold.extDeriv_congr_of_eventuallyEq hA,
      Manifold.extDeriv_bilinear_comp_apply _ (hg.mdifferentiableAt (by simp))
        (hdfs.differentiableWithinAt x), Fin.sum_univ_two, hrem.1, hrem.2,
      show Manifold.extDeriv I df = 0 from
        Manifold.extDeriv_extDeriv ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2 hf)]
    simp [sub_eq_add_neg]
  have hgd : ∀ w : TangentSpace I x,
      NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x w) =
        -(A x ![w] * ((h x)⁻¹ : 𝔸ˣ).1) := fun w => by
    rw [hgh.mfderiv_eq]
    exact (hh.inv_spec hx).2 w
  have hfd : ∀ w : TangentSpace I x, df x ![w] = (h x : 𝔸) * A x ![w] := fun w => by
    rw [hdfv, hfh.mfderiv_eq]
    exact hh.deriv_eq x hx w
  simp only [Connection.curvature, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_one, ContinuousLinearMap.mul_apply',
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  rw [hd, hgd, hgd, hfd, hfd]
  simp only [neg_mul, mul_assoc, Units.inv_mul_cancel_left]
  abel

/-- A connection which has a primitive near every point is flat. -/
theorem isFlat_of_forall_exists_isUnitPrimitiveOn
    (hA : ∀ z : M, ∃ (U : Set M) (h : M → 𝔸ˣ), IsOpen U ∧ z ∈ U ∧ IsUnitPrimitiveOn A U h) :
    A.IsFlat := fun x => by
  obtain ⟨U, h, hU, hxU, hh⟩ := hA x
  exact hh.curvature_eq_zero hU hxU

end General

section SpecialLinear

open scoped Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {n : ℕ}

/-- **The connection of local primitives.**  Smooth functions of determinant one on the sets of
an open cover of a compact manifold, with locally constant quotients on the overlaps, are
primitives of one flat connection for `SL(n, ℂ)`. -/
theorem exists_connection_of_unitPrimitives {ι : Type*} {U : ι → Set M}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {h : ι → M → (Matrix (Fin n) (Fin n) ℂ)ˣ}
    (hs : ∀ i, ∀ x ∈ U i, ContMDiffAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
      (fun y => (h i y : Matrix (Fin n) (Fin n) ℂ)) x)
    (hdet : ∀ i, ∀ x ∈ U i, (h i x : Matrix (Fin n) (Fin n) ℂ).det = 1)
    (hq : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, h j y * (h i y)⁻¹ = h j x * (h i x)⁻¹) :
    ∃ A : Connection I M (specialLinearMker n), A.IsFlat ∧
      ∀ i, IsUnitPrimitiveOn A (U i) (h i) := by
  classical
  choose idx hidx using hcov
  choose f hf hfh using fun x => exists_contMDiff_eventuallyEq (hU (idx x)) (hs _) (hidx x)
  have hV : ∀ x, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U (idx x) ∧ ∀ y ∈ V,
      f x =ᶠ[𝓝 y] fun z => (h (idx x) z : Matrix (Fin n) (Fin n) ℂ) := fun x => by
    obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1
      (inter_mem ((hU (idx x)).mem_nhds (hidx x)) (hfh x).eventuallyEq_nhds)
    exact ⟨V, hVo, hxV, fun y hy => (hV hy).1, fun y hy => (hV hy).2⟩
  choose V hVo hxV hVU hVf using hV
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo fun x _ => mem_iUnion.2 ⟨x, hxV x⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (M := M) isClosed_univ
    (fun k : t => V k) (fun k => hVo k) fun x _ => by
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact mem_iUnion.2 ⟨⟨k, hk⟩, hxk⟩
  let g : t → M → Matrix (Fin n) (Fin n) ℂ := fun k y =>
    φ k y • (((h (idx k) y)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)
  have hg : ∀ k, ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ (g k) := fun k y => by
    by_cases hy : y ∈ tsupport (φ k)
    · refine ((φ k).contMDiff.contMDiffAt).smul ?_
      have he : (fun z => ((h (idx k) z)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).1) =
          fun z => Ring.inverse (h (idx k) z : Matrix (Fin n) (Fin n) ℂ) :=
        funext fun z => (Ring.inverse_unit _).symm
      rw [he]
      exact ContDiffAt.comp_contMDiffAt (g := Ring.inverse)
        (contDiffAt_ringInverse ℝ (h (idx k) y)) (hs _ y (hVU k (hφ k hy)))
    · refine (contMDiffAt_const (c := (0 : Matrix (Fin n) (Fin n) ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [g, hz]
  let η : t → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ := fun k y =>
    ((ContinuousLinearMap.mul ℝ _) (g k y)).compContinuousAlternatingMap
      (Manifold.extDeriv I (fun z =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I z) (Fin 0) (f k z)) y)
  have hη : Manifold.IsSmoothForm I (∑ k, η k) := by
    refine Finset.sum_induction _ (Manifold.IsSmoothForm I) (fun _ _ => Manifold.IsSmoothForm.add)
      Manifold.isSmoothForm_zero fun k _ => ?_
    exact Manifold.IsSmoothForm.bilinear_comp _ (hg k)
      ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2 (hf k)).extDeriv
  let L : ι → (x : M) → TangentSpace I x → Matrix (Fin n) (Fin n) ℂ := fun i x v =>
    ((h i x)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).1 *
      NormedSpace.fromTangentSpace (h i x : Matrix (Fin n) (Fin n) ℂ)
        (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
          (fun y => (h i y : Matrix (Fin n) (Fin n) ℂ)) x v)
  have hL : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ v, L j x v = L i x v := by
    intro i j x hx v
    set c := h j x * (h i x)⁻¹ with hc
    have hev : (fun y => (h j y : Matrix (Fin n) (Fin n) ℂ)) =ᶠ[𝓝 x]
        (fun _ => (c : Matrix (Fin n) (Fin n) ℂ)) *
          fun y => (h i y : Matrix (Fin n) (Fin n) ℂ) := by
      filter_upwards [hq i j x hx] with y hy
      show (h j y : Matrix (Fin n) (Fin n) ℂ) =
        ((c * h i y : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)
      rw [hc, ← hy, inv_mul_cancel_right]
    have hd := ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ))
      (c : Matrix (Fin n) (Fin n) ℂ) x).mul'
        ((hs i x hx.1).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [← hev.mfderiv_eq] at hd
    show ((h j x)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).1 * _ = _
    refine (congrArg (fun T : TangentSpace I x →L[ℝ] Matrix (Fin n) (Fin n) ℂ =>
      ((h j x)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).1 * T v) hd).trans ?_
    change ((h j x)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).1 *
      ((c : Matrix (Fin n) (Fin n) ℂ) *
        NormedSpace.fromTangentSpace (h i x : Matrix (Fin n) (Fin n) ℂ)
          (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
            (fun y => (h i y : Matrix (Fin n) (Fin n) ℂ)) x v) +
        (0 : Matrix (Fin n) (Fin n) ℂ) * (h i x : Matrix (Fin n) (Fin n) ℂ)) = _
    rw [zero_mul, add_zero, ← mul_assoc, ← Units.val_mul, hc, inv_mul_cancel_left]
  have hval : ∀ i, ∀ x ∈ U i, ∀ v, (∑ k, η k) x ![v] = L i x v := by
    intro i x hx v
    have hk : ∀ k : t, η k x ![v] = φ k x • L i x v := fun k => by
      by_cases h0 : φ k x = 0
      · simp [η, g, h0]
      · have hxk : x ∈ V k := hφ k (subset_tsupport _ h0)
        show g k x * Manifold.extDeriv I _ x ![v] = _
        rw [Manifold.extDeriv_constOfIsEmpty_apply _ _ ((hf k).mdifferentiableAt (by simp)),
          (hVf k x hxk).mfderiv_eq, ← hL i (idx k) x ⟨hx, hVU k hxk⟩]
        exact smul_mul_assoc _ _ _
    have hsum := φ.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype] at hsum
    rw [Finset.sum_apply, ContinuousAlternatingMap.sum_apply, Finset.sum_congr rfl fun k _ => hk k,
      ← Finset.sum_smul, hsum, one_smul]
  have hmem : ∀ x (v : Fin 1 → TangentSpace I x),
      (∑ k, η k) x v ∈ lieAlgebra (specialLinearMker n) := by
    intro x v
    rw [show v = ![v 0] by funext i; fin_cases i; rfl, hval _ x (hidx x),
      mem_lieAlgebra_mker_det_iff]
    set i := idx x
    have hd : Differentiable ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) := by
      simp only [funext fun Y : Matrix (Fin n) (Fin n) ℂ => Matrix.det_apply' Y]
      exact (ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun k _ =>
        ((Matrix.entryLinearMap ℝ ℂ (σ k) k).toContinuousLinearMap).contDiff (n := 1))
        ).differentiable one_ne_zero
    have hev : (fun y => (h i y : Matrix (Fin n) (Fin n) ℂ).det) =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
      filter_upwards [(hU i).mem_nhds (hidx x)] with y hy
      exact hdet i y hy
    have hc := ((hd _).hasFDerivAt.hasMFDerivAt.comp x
      ((hs i x (hidx x)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h0 := congrArg (fun T : TangentSpace I x →L[ℝ] ℂ => T (v 0))
      ((hev.mfderiv_eq.trans mfderiv_const).symm.trans hc)
    rw [← fderiv_det_mul (hdet i x (hidx x))]
    refine (congrArg _ (Units.mul_inv_cancel_left _ _)).trans h0.symm
  let A : Connection I M (specialLinearMker n) := ⟨∑ k, η k, hη, hmem⟩
  have hprim : ∀ i, IsUnitPrimitiveOn A (U i) (h i) := fun i => ⟨hs i, fun x hx v => by
    show _ = (h i x : Matrix (Fin n) (Fin n) ℂ) * (∑ k, η k) x ![v]
    rw [hval i x hx v]
    exact (Units.mul_inv_cancel_left _ _).symm⟩
  exact ⟨A, isFlat_of_forall_exists_isUnitPrimitiveOn fun x =>
    ⟨U (idx x), h (idx x), hU _, hidx x, hprim _⟩, hprim⟩

end SpecialLinear

end Gauge

end
