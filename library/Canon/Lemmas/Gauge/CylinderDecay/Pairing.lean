/-
Change of coordinates, Stokes' formula and the symmetry of the rotation for a coordinate model.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Model
import Canon.Lemmas.Gauge.CylinderDecay.Integral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Determinant

/-!
# Integration on a coordinate model

A family of functions on the domains of the coordinate systems that changes as a density has one
integral, whatever the partition of unity.  From this and the vanishing of the sum of the
differentials of the partition the rotation is symmetric for the `L²` pairing and the divergence
is minus the adjoint of the covariant derivative.

## Main results

* `Gauge.CylinderDecay.Model.integral_overlap`: the change of coordinates.
* `Gauge.CylinderDecay.Model.sum_integral_pd_φ_mul_eq_zero`: the differentials of the partition
  pair to zero with a vector density.
* `Gauge.CylinderDecay.Model.sum_integral_inner_covRot`: the rotation is symmetric.
* `Gauge.CylinderDecay.Model.sum_integral_inner_covd`: the divergence is adjoint to minus the
  covariant derivative.
* `Gauge.CylinderDecay.Model.exists_setIntegral_le_energy`: the energy controls the square
  integral on compact sets of every coordinate system.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Function

noncomputable section

namespace Gauge.CylinderDecay

/-- The determinant of the differential of a map of coordinates is that of its matrix of partial
derivatives. -/
theorem det_fderiv_eq (f : Coord → Coord) (x : Coord) :
    (fderiv ℝ f x).det = (jac f x).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', ← Matrix.det_transpose]
  congr 1

/-- The chain rule for a partial derivative. -/
theorem pd_comp {h : Coord → ℝ} {f : Coord → Coord} {x : Coord}
    (hh : DifferentiableAt ℝ h (f x)) (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    pd i (fun y => h (f y)) x = ∑ j, jac f x i j * pd j h (f x) := by
  have e : pd i (fun y => h (f y)) x = fderiv ℝ h (f x) (pd i f x) := by
    rw [pd, show (fun y => h (f y)) = h ∘ f from rfl, fderiv_comp x hh hf]
    rfl
  rw [e]
  conv_lhs => rw [pi_eq_sum_univ' (pd i f x)]
  simp only [map_sum, map_smul, smul_eq_mul, jac, Matrix.of_apply, pd]

/-- The action of weights on one-forms, paired with a one-form. -/
theorem sum_inner_weight (N : Coord → Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → Coord → Fib)
    (x : Coord) :
    ∑ i, ⟪u i x, weight N v i x⟫ = ∑ i, ∑ j, N x i j * ⟪u i x, v j x⟫ := by
  simp [weight, inner_sum, real_inner_smul_right]

namespace Model

variable {ι : Type*} [Fintype ι] (Y : Model ι)

/-- A change of coordinates is undone by the opposite one. -/
theorem τ_τ {γ δ : ι} {x : Coord} (hx : x ∈ Y.O γ δ) : Y.τ δ γ (Y.τ γ δ x) = x := by
  obtain ⟨-, h⟩ := Y.τ_trans γ δ γ x hx (Y.τ_mem γ δ hx)
  rw [← h, Y.τ_self γ x (Y.O_subset γ δ hx)]

/-- A change of coordinates has a differential on its overlap. -/
theorem differentiableAt_τ {γ δ : ι} {x : Coord} (hx : x ∈ Y.O γ δ) :
    DifferentiableAt ℝ (Y.τ γ δ) x :=
  differentiableAt_of_contDiffOn (Y.isOpen_O γ δ) (Y.τ_smooth γ δ) hx

/-- The function of the partition of a system has compact support. -/
theorem hasCompactSupport_φ (γ : ι) : HasCompactSupport (Y.φ γ γ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    ((Y.φ_support γ).trans (openBox_subset_Icc _ _))

/-- The function of the partition of a system has its support in the domain. -/
theorem tsupport_φ_subset (γ : ι) : tsupport (Y.φ γ γ) ⊆ Y.Q γ :=
  (Y.φ_support γ).trans (Y.innerBox_subset_Q γ)

/-- A function continuous on a domain times the function of the partition is integrable. -/
theorem integrable_φ_mul {γ : ι} {f : Coord → ℝ} (hf : ContinuousOn f (Y.Q γ)) :
    Integrable fun x => Y.φ γ γ x * f x :=
  integrable_mul_of_tsupport_subset (Y.isOpen_Q γ) (Y.φ_smooth γ).continuous
    (Y.hasCompactSupport_φ γ) hf (Y.tsupport_φ_subset γ)

/-- **Change of coordinates.**  Functions with supports in the two sides of an overlap, one the
transform of the other as a density, have the same integral. -/
theorem integral_overlap {γ δ : ι} {F G : Coord → ℝ} (hF : ∀ x, x ∉ Y.O γ δ → F x = 0)
    (hG : ∀ y, y ∉ Y.O δ γ → G y = 0)
    (h : ∀ x ∈ Y.O γ δ, F x = (jac (Y.τ γ δ) x).det * G (Y.τ γ δ x)) :
    ∫ x, F x = ∫ y, G y := by
  have hinj : InjOn (Y.τ γ δ) (Y.O γ δ) := fun a ha b hb hab => by
    rw [← Y.τ_τ ha, ← Y.τ_τ hb, hab]
  have him : Y.τ γ δ '' Y.O γ δ = Y.O δ γ := by
    refine (image_subset_iff.2 (Y.τ_mem γ δ)).antisymm fun y hy => ?_
    exact ⟨Y.τ δ γ y, Y.τ_mem δ γ hy, Y.τ_τ hy⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hG, ← him,
    integral_image_eq_integral_abs_det_fderiv_smul volume (Y.isOpen_O γ δ).measurableSet
      (fun x hx => (Y.differentiableAt_τ hx).hasFDerivAt.hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun (Y.isOpen_O γ δ).measurableSet fun x hx => ?_
  simp [h x hx, det_fderiv_eq, abs_of_pos (Y.det_pos γ δ x hx)]

/-- The function `δ` of the partition, in the coordinates `γ`, times that of `γ` vanishes off the
overlap. -/
theorem φ_mul_φ_eq_zero {γ δ : ι} {x : Coord} (hx : x ∉ Y.O γ δ) :
    Y.φ γ γ x * Y.φ γ δ x = 0 := by
  by_cases hQ : x ∈ Y.Q γ
  · simp [Y.φ_eq_zero γ δ x hQ hx]
  · simp [image_eq_zero_of_notMem_tsupport fun h => hQ (Y.tsupport_φ_subset γ h)]

/-- **Stokes' formula.**  A vector density pairs to zero with the differentials of the partition
of unity. -/
theorem sum_integral_pd_φ_mul_eq_zero {w : ι → Fin 3 → Coord → ℝ}
    (hw : ∀ γ i, ContinuousOn (w γ i) (Y.Q γ))
    (ht : ∀ γ δ, ∀ x ∈ Y.O γ δ, ∀ j,
      ∑ i, jac (Y.τ γ δ) x i j * w γ i x =
        (jac (Y.τ γ δ) x).det * w δ j (Y.τ γ δ x)) :
    ∑ γ, ∑ i, ∫ x, pd i (Y.φ γ γ) x * w γ i x = 0 := by
  have hsupp : ∀ γ i, tsupport (pd i (Y.φ γ γ)) ⊆ Y.Q γ := fun γ i =>
    (tsupport_pd_subset _ i).trans (Y.tsupport_φ_subset γ)
  have hint : ∀ γ δ i, Integrable fun x => pd i (Y.φ γ γ) x * (Y.φ γ δ x * w γ i x) :=
    fun γ δ i => integrable_mul_of_tsupport_subset (Y.isOpen_Q γ)
      (contDiff_pd (Y.φ_smooth γ) i).continuous
      ((Y.hasCompactSupport_φ γ).of_isClosed_subset (isClosed_tsupport _) (tsupport_pd_subset _ i))
      ((Y.φ_smoothOn γ δ).continuousOn.mul (hw γ i)) (hsupp γ i)
  have hint' : ∀ δ γ i, Integrable fun y => Y.φ δ δ y * (pd i (Y.φ δ γ) y * w δ i y) :=
    fun δ γ i => Y.integrable_φ_mul
      ((contDiffOn_pd (Y.isOpen_Q δ) (Y.φ_smoothOn δ γ) i).continuousOn.mul (hw δ i))
  have hsplit : ∀ γ i, ∫ x, pd i (Y.φ γ γ) x * w γ i x =
      ∑ δ, ∫ x, pd i (Y.φ γ γ) x * (Y.φ γ δ x * w γ i x) := by
    intro γ i
    rw [← integral_finsetSum _ fun δ _ => hint γ δ i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Y.Q γ
    · simp only [← Finset.mul_sum, ← Finset.sum_mul, Y.φ_sum γ x hx, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hsupp γ i h)]
  have hswap : ∀ γ δ, ∑ i, ∫ x, pd i (Y.φ γ γ) x * (Y.φ γ δ x * w γ i x) =
      ∑ i, ∫ y, Y.φ δ δ y * (pd i (Y.φ δ γ) y * w δ i y) := by
    intro γ δ
    rw [← integral_finsetSum _ fun i _ => hint γ δ i,
      ← integral_finsetSum _ fun i _ => hint' δ γ i]
    refine Y.integral_overlap (γ := γ) (δ := δ) (fun x hx => ?_) (fun y hy => ?_) fun x hx => ?_
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hQ : x ∈ Y.Q γ
      · simp [Y.φ_eq_zero γ δ x hQ hx]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hQ (hsupp γ i h)]
    · refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hQ : y ∈ Y.Q δ
      · have h0 : pd i (Y.φ δ γ) y = 0 := by
          have hmin : IsLocalMin (Y.φ δ γ) y := Eventually.of_forall fun z => by
            rw [Y.φ_eq_zero δ γ y hQ hy]
            exact Y.φ_nonneg δ γ z
          simp [pd, hmin.fderiv_eq_zero]
        simp [h0]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hQ (Y.tsupport_φ_subset δ h)]
    · have hd : ∀ i, pd i (Y.φ γ γ) x =
          ∑ j, jac (Y.τ γ δ) x i j * pd j (Y.φ δ γ) (Y.τ γ δ x) := fun i => by
        rw [← pd_comp (differentiableAt_of_contDiffOn (Y.isOpen_Q δ) (Y.φ_smoothOn δ γ)
          (Y.O_subset δ γ (Y.τ_mem γ δ hx))) (Y.differentiableAt_τ hx) i]
        refine pd_congr ?_ i
        filter_upwards [(Y.isOpen_O γ δ).mem_nhds hx] with z hz
        exact Y.φ_trans γ δ γ z hz
      rw [Finset.sum_congr rfl fun i _ => by rw [hd i, Finset.sum_mul], Finset.sum_comm,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e := ht γ δ x hx j
      calc ∑ i, jac (Y.τ γ δ) x i j * pd j (Y.φ δ γ) (Y.τ γ δ x) * (Y.φ γ δ x * w γ i x)
          = pd j (Y.φ δ γ) (Y.τ γ δ x) * Y.φ γ δ x *
              ∑ i, jac (Y.τ γ δ) x i j * w γ i x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [e, Y.φ_trans γ δ δ x hx]; ring
  calc ∑ γ, ∑ i, ∫ x, pd i (Y.φ γ γ) x * w γ i x
      = ∑ γ, ∑ δ, ∑ i, ∫ x, pd i (Y.φ γ γ) x * (Y.φ γ δ x * w γ i x) := by
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => hsplit γ i
    _ = ∑ δ, ∑ γ, ∑ i, ∫ y, Y.φ δ δ y * (pd i (Y.φ δ γ) y * w δ i y) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ _ => hswap γ δ
    _ = 0 := by
        refine Finset.sum_eq_zero fun δ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← integral_finsetSum _ fun γ _ => hint' δ γ i]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ Y.Q δ
        · have h1 : (fun z => ∑ γ, Y.φ δ γ z) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
            filter_upwards [(Y.isOpen_Q δ).mem_nhds hy] with z hz using Y.φ_sum δ z hz
          have h2 : ∑ γ, pd i (Y.φ δ γ) y = 0 := by
            have h3 := h1.fderiv_eq (𝕜 := ℝ)
            rw [fderiv_fun_sum fun γ _ =>
              differentiableAt_of_contDiffOn (Y.isOpen_Q δ) (Y.φ_smoothOn δ γ) hy] at h3
            simpa [pd] using congr($h3 (Pi.single i 1))
          simp [← Finset.mul_sum, ← Finset.sum_mul, h2]
        · simp [image_eq_zero_of_notMem_tsupport fun h => hy (Y.tsupport_φ_subset δ h)]

/-- The pairings of the components of two one-forms on an overlap. -/
theorem inner_trans {u v : ι → Fin 3 → Coord → Fib} (hu : Y.IsForm u) (hv : Y.IsForm v)
    {γ δ : ι} {x : Coord} (hx : x ∈ Y.O γ δ) (i k : Fin 3) :
    ⟪u γ i x, v γ k x⟫ = ∑ j, ∑ l, jac (Y.τ γ δ) x i j * jac (Y.τ γ δ) x k l *
      ⟪u δ j (Y.τ γ δ x), v δ l (Y.τ γ δ x)⟫ := by
  rw [hu.trans γ δ x hx, hv.trans γ δ x hx, (Y.g_isRot γ δ x hx).inner_map]
  simp [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- The entries of the law by which the matrices of the metric change. -/
theorem N_trans_apply {γ δ : ι} {x : Coord} (hx : x ∈ Y.O γ δ) (j l : Fin 3) :
    (jac (Y.τ γ δ) x).det * Y.N δ (Y.τ γ δ x) j l =
      ∑ i, ∑ k, jac (Y.τ γ δ) x i j * Y.N γ x i k * jac (Y.τ γ δ) x k l := by
  have h := congr($(Y.N_trans γ δ x hx) j l)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul] at h
  rw [h, Finset.sum_comm]

/-- The density of the pairing changes as a density. -/
theorem density_trans {u v : ι → Fin 3 → Coord → Fib} (hu : Y.IsForm u) (hv : Y.IsForm v)
    {γ δ : ι} {x : Coord} (hx : x ∈ Y.O γ δ) :
    Y.density u v γ x = (jac (Y.τ γ δ) x).det * Y.density u v δ (Y.τ γ δ x) := by
  rw [density, density, sum_inner_weight, sum_inner_weight]
  simp only [Y.inner_trans hu hv hx, Finset.mul_sum]
  calc ∑ i, ∑ k, ∑ j, ∑ l, Y.N γ x i k * (jac (Y.τ γ δ) x i j * jac (Y.τ γ δ) x k l *
        ⟪u δ j (Y.τ γ δ x), v δ l (Y.τ γ δ x)⟫)
      = ∑ j, ∑ l, ∑ i, ∑ k, Y.N γ x i k * (jac (Y.τ γ δ) x i j * jac (Y.τ γ δ) x k l *
        ⟪u δ j (Y.τ γ δ x), v δ l (Y.τ γ δ x)⟫) := by
        simp only [Fin.sum_univ_three]
        ring
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [← mul_assoc, Y.N_trans_apply hx, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring

/-- The cross product of two one-forms is a vector density. -/
theorem cross_trans {u v : ι → Fin 3 → Coord → Fib} (hu : Y.IsForm u) (hv : Y.IsForm v)
    {γ δ : ι} {x : Coord} (hx : x ∈ Y.O γ δ) (j : Fin 3) :
    ∑ i, jac (Y.τ γ δ) x i j *
        (⟪u γ (i + 1) x, v γ (i + 2) x⟫ - ⟪u γ (i + 2) x, v γ (i + 1) x⟫) =
      (jac (Y.τ γ δ) x).det * (⟪u δ (j + 1) (Y.τ γ δ x), v δ (j + 2) (Y.τ γ δ x)⟫ -
        ⟪u δ (j + 2) (Y.τ γ δ x), v δ (j + 1) (Y.τ γ δ x)⟫) := by
  simp only [Y.inner_trans hu hv hx, Fin.sum_univ_three, Matrix.det_fin_three,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;>
    ring

/-- A section paired with the weighted components of a one-form is a vector density. -/
theorem section_weight_trans {s : ι → Coord → Fib} {u : ι → Fin 3 → Coord → Fib}
    (hs : Y.IsSection s) (hu : Y.IsForm u) {γ δ : ι} {x : Coord} (hx : x ∈ Y.O γ δ) (j : Fin 3) :
    ∑ i, jac (Y.τ γ δ) x i j * ⟪s γ x, weight (Y.N γ) (u γ) i x⟫ =
      (jac (Y.τ γ δ) x).det * ⟪s δ (Y.τ γ δ x), weight (Y.N δ) (u δ) j (Y.τ γ δ x)⟫ := by
  have e : ∀ k, ⟪s γ x, u γ k x⟫ =
      ∑ l, jac (Y.τ γ δ) x k l * ⟪s δ (Y.τ γ δ x), u δ l (Y.τ γ δ x)⟫ := fun k => by
    rw [hs.trans γ δ x hx, hu.trans γ δ x hx, (Y.g_isRot γ δ x hx).inner_map]
    simp [inner_sum, real_inner_smul_right]
  simp only [weight, inner_sum, real_inner_smul_right, e, Finset.mul_sum, ← mul_assoc,
    Y.N_trans_apply hx, Finset.sum_mul]
  simp only [Fin.sum_univ_three]
  ring

/-- The rotation is symmetric for the pairing of one-forms. -/
theorem sum_integral_inner_covRot {a u v : ι → Fin 3 → Coord → Fib} (ha : Y.IsConn a)
    (hu : Y.IsForm u) (hv : Y.IsForm v) :
    ∑ γ, ∫ x, Y.φ γ γ x * ∑ i, ⟪covRot (a γ) (u γ) i x, v γ i x⟫ =
      ∑ γ, ∫ x, Y.φ γ γ x * ∑ i, ⟪u γ i x, covRot (a γ) (v γ) i x⟫ := by
  have hs : ∀ {z : ι → Fin 3 → Coord → Fib}, Y.IsForm z →
      ∀ γ i, ContDiffOn ℝ ∞ (covRot (a γ) (z γ) i) (Y.Q γ) := fun hz γ i =>
    (contDiffOn_covd (Y.isOpen_Q γ) (ha.smooth γ) (hz.smooth γ _) _).sub
      (contDiffOn_covd (Y.isOpen_Q γ) (ha.smooth γ) (hz.smooth γ _) _)
  set w : ι → Fin 3 → Coord → ℝ := fun γ i x =>
    ⟪u γ (i + 1) x, v γ (i + 2) x⟫ - ⟪u γ (i + 2) x, v γ (i + 1) x⟫ with hwdef
  have hw : ∀ γ i, ContDiffOn ℝ ∞ (w γ i) (Y.Q γ) := fun γ i =>
    ((hu.smooth γ _).inner ℝ (hv.smooth γ _)).sub ((hu.smooth γ _).inner ℝ (hv.smooth γ _))
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc ∑ γ, ((∫ x, Y.φ γ γ x * ∑ i, ⟪covRot (a γ) (u γ) i x, v γ i x⟫) -
        ∫ x, Y.φ γ γ x * ∑ i, ⟪u γ i x, covRot (a γ) (v γ) i x⟫)
      = ∑ γ, ∑ i, ∫ x, Y.φ γ γ x * pd i (w γ i) x := by
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← integral_sub
          (Y.integrable_φ_mul (continuousOn_finsetSum _ fun i _ =>
            (hs hu γ i).continuousOn.inner (hv.smooth γ i).continuousOn))
          (Y.integrable_φ_mul (continuousOn_finsetSum _ fun i _ =>
            (hu.smooth γ i).continuousOn.inner (hs hv γ i).continuousOn)),
          ← integral_finsetSum _ fun i _ => Y.integrable_φ_mul
            (contDiffOn_pd (Y.isOpen_Q γ) (hw γ i) i).continuousOn]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Y.Q γ
        · have du := fun i => differentiableAt_of_contDiffOn (Y.isOpen_Q γ) (hu.smooth γ i) hx
          have dv := fun i => differentiableAt_of_contDiffOn (Y.isOpen_Q γ) (hv.smooth γ i) hx
          have e : ∀ i, pd i (w γ i) x =
              (⟪covd (a γ) i (u γ (i + 1)) x, v γ (i + 2) x⟫ +
                ⟪u γ (i + 1) x, covd (a γ) i (v γ (i + 2)) x⟫) -
              (⟪covd (a γ) i (u γ (i + 2)) x, v γ (i + 1) x⟫ +
                ⟪u γ (i + 2) x, covd (a γ) i (v γ (i + 1)) x⟫) := fun i => by
            rw [← pd_inner_covd (du _) (dv _), ← pd_inner_covd (du _) (dv _)]
            exact pd_sub ((du _).inner ℝ (dv _)) ((du _).inner ℝ (dv _)) i
          simp only [← Finset.mul_sum, ← mul_sub, e, covRot, inner_sub_left, inner_sub_right,
            Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
            show (0 : Fin 3) + 2 = 2 from rfl,
            show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
            show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
          ring
        · simp [image_eq_zero_of_notMem_tsupport fun h => hx (Y.tsupport_φ_subset γ h)]
    _ = -∑ γ, ∑ i, ∫ x, pd i (Y.φ γ γ) x * w γ i x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => integral_mul_pd (Y.isOpen_Q γ) (Y.φ_smooth γ)
          (Y.hasCompactSupport_φ γ) (hw γ i) (Y.tsupport_φ_subset γ) i
    _ = 0 := by
        rw [Y.sum_integral_pd_φ_mul_eq_zero (fun γ i => (hw γ i).continuousOn)
          (fun γ δ x hx j => Y.cross_trans hu hv hx j), neg_zero]

/-- The weighted components of a smooth one-form are smooth. -/
theorem contDiffOn_weight {u : ι → Fin 3 → Coord → Fib} (hu : Y.IsForm u) (γ : ι) (i : Fin 3) :
    ContDiffOn ℝ ∞ (weight (Y.N γ) (u γ) i) (Y.Q γ) :=
  ContDiffOn.sum fun j _ => (Y.N_smooth γ i j).smul (hu.smooth γ j)

/-- The divergence is minus the adjoint of the covariant derivative. -/
theorem sum_integral_inner_covd {a u : ι → Fin 3 → Coord → Fib} {s : ι → Coord → Fib}
    (ha : Y.IsConn a) (hu : Y.IsForm u) (hs : Y.IsSection s) :
    ∑ γ, ∫ x, Y.φ γ γ x * ∑ i, ⟪covd (a γ) i (s γ) x, weight (Y.N γ) (u γ) i x⟫ =
      -∑ γ, ∫ x, Y.φ γ γ x * ⟪s γ x, covDiv (a γ) (weight (Y.N γ) (u γ)) x⟫ := by
  set w : ι → Fin 3 → Coord → ℝ := fun γ i x => ⟪s γ x, weight (Y.N γ) (u γ) i x⟫ with hwdef
  have hw : ∀ γ i, ContDiffOn ℝ ∞ (w γ i) (Y.Q γ) := fun γ i =>
    (hs.smooth γ).inner ℝ (Y.contDiffOn_weight hu γ i)
  rw [← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib]
  calc ∑ γ, ((∫ x, Y.φ γ γ x * ∑ i, ⟪covd (a γ) i (s γ) x, weight (Y.N γ) (u γ) i x⟫) +
        ∫ x, Y.φ γ γ x * ⟪s γ x, covDiv (a γ) (weight (Y.N γ) (u γ)) x⟫)
      = ∑ γ, ∑ i, ∫ x, Y.φ γ γ x * pd i (w γ i) x := by
        refine Finset.sum_congr rfl fun γ _ => ?_
        simp only [covDiv]
        have hc : ∀ i, ContinuousOn (covd (a γ) i (weight (Y.N γ) (u γ) i)) (Y.Q γ) := fun i =>
          (contDiffOn_covd (Y.isOpen_Q γ) (ha.smooth γ) (Y.contDiffOn_weight hu γ i) i).continuousOn
        rw [← integral_add
          (Y.integrable_φ_mul (continuousOn_finsetSum _ fun i _ =>
            (contDiffOn_covd (Y.isOpen_Q γ) (ha.smooth γ) (hs.smooth γ) i).continuousOn.inner
              (Y.contDiffOn_weight hu γ i).continuousOn))
          (Y.integrable_φ_mul ((hs.smooth γ).continuousOn.inner
            (continuousOn_finsetSum _ fun i _ => hc i))),
          ← integral_finsetSum _ fun i _ => Y.integrable_φ_mul
            (contDiffOn_pd (Y.isOpen_Q γ) (hw γ i) i).continuousOn]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Y.Q γ
        · have ds := differentiableAt_of_contDiffOn (Y.isOpen_Q γ) (hs.smooth γ) hx
          have dw := fun i =>
            differentiableAt_of_contDiffOn (Y.isOpen_Q γ) (Y.contDiffOn_weight hu γ i) hx
          simp only [hwdef, pd_inner_covd ds (dw _) (a := a γ), covDiv, inner_sum,
            ← Finset.mul_sum, ← mul_add, Finset.sum_add_distrib]
        · simp [image_eq_zero_of_notMem_tsupport fun h => hx (Y.tsupport_φ_subset γ h)]
    _ = -∑ γ, ∑ i, ∫ x, pd i (Y.φ γ γ) x * w γ i x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => integral_mul_pd (Y.isOpen_Q γ) (Y.φ_smooth γ)
          (Y.hasCompactSupport_φ γ) (hw γ i) (Y.tsupport_φ_subset γ) i
    _ = 0 := by
        rw [Y.sum_integral_pd_φ_mul_eq_zero (fun γ i => (hw γ i).continuousOn)
          (fun γ δ x hx j => Y.section_weight_trans hs hu hx j), neg_zero]

end Model

end Gauge.CylinderDecay

end
