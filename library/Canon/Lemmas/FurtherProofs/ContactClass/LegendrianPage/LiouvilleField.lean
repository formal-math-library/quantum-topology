/-
Liouville fields on surfaces.
-/
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.ExistsMFDerivEq
import Canon.Lemmas.Manifold.GrayStability.Field
import Canon.Lemmas.Manifold.Integral.CylinderStokes
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.Positive
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Mathlib.Analysis.ODE.ExistUnique
import Canon.Lemmas.Manifold.OneFormFields
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Liouville fields on surfaces

Where the derivative of a one-form on a surface is an area form, the form is its contraction with a
field, whose flow enlarges the area.  So the flow carries no region of finite area into itself.

## Main results

* `FurtherProofs.ContactClass.exists_liouvilleField`: the field.
* `FurtherProofs.ContactClass.not_forall_mem_of_liouville`: no region is carried into itself.
* `FurtherProofs.ContactClass.eventually_mem_image_of_tangent`: a flow slides the curves that are
  tangent to it along themselves.
-/

open Set Function Filter Module MeasureTheory Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] (o : Manifold.Orientation I X) {k : ℕ}
  {α : (x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}

/-- The points where a top form is positive are an open set. -/
theorem isOpen_setOf_formDensity_pos (hα : Manifold.ContinuousInCharts I α) (h : k = finrank ℝ E) :
    IsOpen {x | 0 < Manifold.formDensity I o α h (finBasis ℝ E) x} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hj : ∀ y ∈ (extChartAt I x).source, 0 < Manifold.chartJac I x y := fun y hy =>
    abs_pos.2 (Manifold.det_tangentCoordChange_ne_zero I hy)
  have h1 := (Manifold.isContinuousDensity_formDensity I o hα h (finBasis ℝ E) x).continuousAt
    (extChartAt_source_mem_nhds x)
  filter_upwards [extChartAt_source_mem_nhds (I := I) x, h1.eventually (lt_mem_nhds
    (smul_pos (hj x (mem_extChartAt_source x)) hx))] with y hy hy1
  exact pos_of_mul_pos_right hy1 (hj y hy).le

/-- The density of a multiple of a form. -/
theorem formDensity_fun_smul (f : X → ℝ) (h : k = finrank ℝ E) (x : X) :
    Manifold.formDensity I o (fun x => f x • α x) h (finBasis ℝ E) x =
      f x * Manifold.formDensity I o α h (finBasis ℝ E) x :=
  mul_left_comm _ _ _

/-- A top form is zero where its density is. -/
theorem formDensity_ne_zero (h : k = finrank ℝ E) {x : X} (hx : α x ≠ 0) :
    Manifold.formDensity I o α h (finBasis ℝ E) x ≠ 0 := by
  let b : Basis (Fin k) ℝ (TangentSpace I x) := (finBasis ℝ E).reindex (finCongr h.symm)
  have hb : ⇑b = fun i => finBasis ℝ E (Fin.cast h i) :=
    funext fun i => Basis.reindex_apply (finBasis ℝ E) (finCongr h.symm) i
  refine mul_ne_zero ?_ fun h0 => hx (ContinuousAlternatingMap.toAlternatingMap_injective
    ((AlternatingMap.map_basis_eq_zero_iff b _).1 ((congrArg (α x) hb).trans h0)))
  unfold Manifold.frameSign
  split_ifs <;> norm_num

variable [MeasurableSpace E] [BorelSpace E] [T2Space X] [CompactSpace X]

/-- A top form that is nowhere negative has no negative integral. -/
theorem integral_nonneg_of_formDensity_nonneg (h : k = finrank ℝ E)
    (hα : ∀ x, 0 ≤ Manifold.formDensity I o α h (finBasis ℝ E) x) :
    0 ≤ Manifold.integral I o α := by
  rw [Manifold.integral, dif_pos h]
  refine (finsum_nonneg fun c => ?_).trans_eq (Manifold.chartSum_eq_finsum_chartIntegral I o α h
    (finBasis ℝ E) (finBasis ℝ E).addHaar (fun c => ⇑((Manifold.chartPartition I X).1 c)) id).symm
  refine integral_nonneg fun y => ?_
  exact smul_nonneg (mul_nonneg ((Manifold.chartPartition I X).1.nonneg _ _) (abs_nonneg _)) (hα _)

end Density

section Region

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- A two-form on the plane in coordinates. -/
theorem apply_eq_mul_det (D : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    D ![u, v] = D (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis * (u 0 * v 1 - u 1 * v 0) := by
  have h := congrArg (fun g => g ![u, v])
    (D.toAlternatingMap.eq_smul_basis_det (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
  simp only [AlternatingMap.smul_apply, Basis.det_apply, Matrix.det_fin_two, smul_eq_mul] at h
  refine h.trans (congrArg (D _ * ·) ?_)
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- In dimension two, the wedge of a covector and a contraction of an area form. -/
theorem mul_sub_mul_eq_mul (l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (D : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ) (y u v : EuclideanSpace ℝ (Fin 2)) :
    l u * D ![y, v] - l v * D ![y, u] = l y * D ![u, v] := by
  set e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis with he
  have hl : ∀ x, l x = x 0 * l (e 0) + x 1 * l (e 1) := fun x => by
    conv_lhs => rw [← e.sum_repr x, Fin.sum_univ_two, map_add, map_smul, map_smul]
    simp [he]
  rw [apply_eq_mul_det, apply_eq_mul_det, apply_eq_mul_det, hl u, hl v, hl y]
  ring

/-- Vectors that span no area are multiples of each other. -/
theorem exists_eq_smul_of_apply_eq_zero {D : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ}
    (hD : D ≠ 0) {y v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (h : D ![y, v] = 0) :
    ∃ c : ℝ, y = c • v := by
  have h1 : y 0 * v 1 - y 1 * v 0 = 0 := by
    refine (mul_eq_zero.1 ((apply_eq_mul_det D y v).symm.trans h)).resolve_left fun h0 => hD ?_
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [show w = ![w 0, w 1] by ext i; fin_cases i <;> rfl, apply_eq_mul_det, h0, zero_mul]
    rfl
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h0
    exact hv (PiLp.ext h0)
  refine ⟨y k / v k, PiLp.ext fun i => ?_⟩
  rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]
  fin_cases k <;> fin_cases i <;>
    first | rfl | exact sub_eq_zero.1 h1 | exact (sub_eq_zero.1 h1).symm

/-- The contraction of a combination of two vectors with a two-form. -/
theorem apply_smul_add_smul (D : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ) (r t : ℝ)
    (y u v : EuclideanSpace ℝ (Fin 2)) : D ![r • y + t • u, v] = r * D ![y, v] + t * D ![u, v] := by
  have hD : ∀ u v, D ![u, v] = D.curryLeft u ![v] := fun _ _ => rfl
  rw [hD, map_add, map_smul, map_smul]
  rfl

/-- The vectors with a given contraction are a convex set. -/
theorem convex_contraction (D : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ)
    (a : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) (p : Prop) :
    Convex ℝ {e | p → ∀ v, D ![e, v] = a ![v]} := by
  rintro u hu w hw r t - - hrt hp v
  rw [apply_smul_add_smul, hu hp v, hw hp v, ← add_mul, hrt, one_mul]

/-- The vector with a given contraction in terms of two vectors. -/
theorem contraction_solve {D : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ}
    (a : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) {y u : EuclideanSpace ℝ (Fin 2)}
    (h : D ![y, u] ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    D ![((D ![y, u])⁻¹ * a ![u]) • y + (-((D ![y, u])⁻¹ * a ![y])) • u, v] = a ![v] := by
  have h1 := mul_sub_mul_eq_mul (GrayTrick.toLinear a) D y u v
  simp only [GrayTrick.toLinear_apply] at h1
  rw [apply_smul_add_smul]
  field_simp
  linear_combination h1

/-- **Liouville fields.**  On a closed set where the derivative of a one-form `b` on a surface has
no zeros there is a smooth field whose contraction with it is `b`. -/
theorem exists_liouvilleField [T2Space X] [SigmaCompactSpace X]
    {b : (x : X) → TangentSpace (𝓡 2) x [⋀^Fin 1]→L[ℝ] ℝ} (hb : Manifold.IsSmoothForm (𝓡 2) b)
    {K : Set X} (hK : IsClosed K) (hD : ∀ x ∈ K, Manifold.extDeriv (𝓡 2) b x ≠ 0) :
    ∃ Y : (x : X) → TangentSpace (𝓡 2) x,
      ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 2) X)) ∧
      ∀ x ∈ K, ∀ v, Manifold.extDeriv (𝓡 2) b x ![Y x, v] = b x ![v] := by
  set D := Manifold.extDeriv (𝓡 2) b
  have hconv : ∀ x, Convex ℝ {e : TangentSpace (𝓡 2) x | x ∈ K → ∀ v, D x ![e, v] = b x ![v]} :=
    fun x => convex_contraction (D x) (b x) (x ∈ K)
  have hloc : ∀ x₀ : X, ∃ U ∈ 𝓝 x₀, ∃ Y : (x : X) → TangentSpace (𝓡 2) x,
      ContMDiffOn (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 2) X)) U ∧
      ∀ x ∈ U, x ∈ K → ∀ v, D x ![Y x, v] = b x ![v] := by
    intro x₀
    by_cases hx₀ : x₀ ∈ K
    swap
    · exact ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx₀, fun _ => 0,
        (contMDiff_zeroSection ℝ (TangentSpace (𝓡 2) (M := X))).contMDiffOn,
        fun x hx hxK => absurd hxK hx⟩
    obtain ⟨v, hv⟩ : ∃ v, D x₀ v ≠ 0 := by
      by_contra! h
      exact hD x₀ hx₀ (ContinuousAlternatingMap.ext h)
    choose σ hσ hσ₀ using fun i : Fin 2 => exists_contMDiff_vectorField_eq (𝓡 2) (x := x₀) (v i)
    have hB : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun x => b x ![σ i x] := fun i =>
      hb.contMDiff_apply_vectorField (hσ i)
    have hW : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun x => D x ![σ 0 x, σ 1 x] :=
      hb.extDeriv.contMDiff_apply_vectorFields (hσ 0) (hσ 1)
    have hW₀ : D x₀ ![σ 0 x₀, σ 1 x₀] ≠ 0 := by
      rw [hσ₀, hσ₀]
      convert hv using 2
      ext i
      fin_cases i <;> rfl
    have hWi : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => (D x ![σ 0 x, σ 1 x])⁻¹)
        {x | D x ![σ 0 x, σ 1 x] ≠ 0} := hW.contMDiffOn.inv₀ fun x hx => hx
    refine ⟨{x | D x ![σ 0 x, σ 1 x] ≠ 0},
      (isOpen_ne_fun hW.continuous continuous_const).mem_nhds hW₀, fun x =>
        ((D x ![σ 0 x, σ 1 x])⁻¹ * b x ![σ 1 x]) • σ 0 x +
          (-((D x ![σ 0 x, σ 1 x])⁻¹ * b x ![σ 0 x])) • σ 1 x, ?_, fun x hx _ v => ?_⟩
    · exact ((hWi.mul (hB 1).contMDiffOn).smul_section (hσ 0).contMDiffOn).add_section
        ((hWi.mul (hB 0).contMDiffOn).neg.smul_section (hσ 1).contMDiffOn)
    · exact contraction_solve (b x) hx v
  obtain ⟨Y, hY⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 2)
    (TangentSpace (𝓡 2) (M := X)) _ hconv hloc
  exact ⟨Y, Y.contMDiff, hY⟩

omit [IsManifold (𝓡 2) ∞ X] in
/-- The differential of a function vanishes at its zeros if it is nowhere negative. -/
theorem mfderiv_eq_zero_of_nonneg {f : X → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, 0 ≤ f x) {x : X} (hx : f x = 0) : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x = 0 := by
  have h1 : IsLocalMin (f ∘ (extChartAt (𝓡 2) x).symm) (extChartAt (𝓡 2) x x) :=
    .of_forall fun z => by
      rw [comp_apply, extChartAt_to_inv, hx]
      exact hf0 _
  refine (hf.mdifferentiableAt (by simp)).mfderiv.trans ?_
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact h1.fderiv_eq_zero

variable [T2Space X] [CompactSpace X]

/-- **No region of finite area is carried into itself by a flow that enlarges the area.** -/
theorem not_forall_mem_of_liouville (o : Manifold.Orientation (𝓡 2) X)
    {b : (x : X) → TangentSpace (𝓡 2) x [⋀^Fin 1]→L[ℝ] ℝ} (hb : Manifold.IsSmoothForm (𝓡 2) b)
    {Y : (x : X) → TangentSpace (𝓡 2) x}
    (hY : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 2) X))
    {φ : ℝ → X → X} (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × X => φ p.1 p.2)
    (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hc : ∀ x, IsMIntegralCurve (fun t => φ t x) Y) {W : Set X} (hW : IsOpen W)
    (hne : W.Nonempty)
    (hbY : ∀ x ∈ W, ∀ v, Manifold.extDeriv (𝓡 2) b x ![Y x, v] = b x ![v])
    (hpos : ∀ x ∈ closure W, 0 < Manifold.formDensity (𝓡 2) o (Manifold.extDeriv (𝓡 2) b)
      finrank_euclideanSpace_fin.symm (finBasis ℝ (EuclideanSpace ℝ (Fin 2))) x) :
    ¬∀ t, ∀ x ∈ W, φ t x ∈ W := fun hinv => by
  have hk : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  set D := Manifold.extDeriv (𝓡 2) b with hD
  have hDs : Manifold.IsSmoothForm (𝓡 2) D := hb.extDeriv
  obtain ⟨f, hfW, hf, hf0⟩ := hW.exists_contMDiff_support_eq (n := ⊤) (𝓡 2)
  set F : ℝ → X → ℝ := fun t x => f (φ (-t) x)
  set G : X → ℝ := fun x => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x (Y x)
  have hG : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ G := fun x => Manifold.contMDiffAt_mfderiv_apply (hf x) (hY x)
  have hφt : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (φ t) := fun t =>
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hFt : ∀ t, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (F t) := fun t => hf.comp (hφt (-t))
  have hback : ∀ t, ∀ x ∉ W, φ (-t) x ∉ W := fun t x hx h => hx (by
    have h2 := hinv t _ h
    rwa [← hadd, add_neg_cancel, h0] at h2)
  have hfz : ∀ x ∉ W, f x = 0 := fun x hx => by
    rw [← hfW] at hx
    exact notMem_support.1 hx
  have hfφ : ∀ t x, HasDerivAt (fun s => f (φ s x)) (G (φ t x)) t := fun t x =>
    Manifold.hasDerivAt_comp_of_hasMFDerivAt (hf.mdifferentiableAt (by simp)) (hc x t)
  have hFY : ∀ t x, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (F t) x (Y x) = G (φ (-t) x) := fun t x => by
    have h1 : HasDerivAt (fun s => F t (φ s x)) (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (F t) (φ 0 x) (Y (φ 0 x)))
        0 := Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hFt t).mdifferentiableAt (by simp)) (hc x 0)
    have h2 : HasDerivAt (fun s => F t (φ s x)) (G (φ (-t) x)) 0 := by
      have h3 := (hfφ (-t + 0) x).comp_const_add (-t) 0
      simp only [add_zero] at h3
      exact h3.congr_of_eventuallyEq (.of_forall fun s => congrArg f (hadd (-t) s x).symm)
    rw [h0] at h1
    exact h1.unique h2
  -- Stokes' theorem
  set I : ℝ → ℝ := fun t => Manifold.integral (𝓡 2) o fun x => F t x • D x
  have hGs : ∀ t, Manifold.IsSmoothForm (𝓡 2) fun x => (-G (φ (-t) x)) • D x := fun t =>
    Manifold.IsSmoothForm.fun_smul (hG.comp (hφt (-t))).neg hDs
  have hFs : ∀ t, Manifold.IsSmoothForm (𝓡 2) fun x => F t x • D x := fun t =>
    Manifold.IsSmoothForm.fun_smul (hFt t) hDs
  have hst : ∀ t, (fun x => F t x • D x) = fun x => (-G (φ (-t) x)) • D x +
      Manifold.extDeriv (𝓡 2) (fun x => F t x • b x) x := fun t => by
    refine funext fun x => ContinuousAlternatingMap.ext fun v => ?_
    have hF : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (F t) x := (hFt t).mdifferentiableAt (by simp)
    have hv : v = ![v 0, v 1] := by
      ext i
      fin_cases i <;> rfl
    have h1 : Manifold.wedgeOne (𝓡 2) (ContinuousLinearMap.mul ℝ ℝ)
        (Manifold.differential (𝓡 2) (F t)) b x v = G (φ (-t) x) * D x v := by
      rw [hv, Manifold.wedgeOne_apply_one, Manifold.differential_apply hF,
        Manifold.differential_apply hF, ← hFY]
      by_cases hx : x ∈ W
      · rw [← hbY x hx, ← hbY x hx]
        exact mul_sub_mul_eq_mul _ _ _ _ _
      · have h2 : ∀ u, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (F t) x u = 0 := fun u =>
          DFunLike.congr_fun (mfderiv_eq_zero_of_nonneg (hFt t) (fun y => hf0 _)
            (hfz _ (hback t x hx))) u
        exact (congrArg₂ (· - ·) (mul_eq_zero_of_left (h2 (v 0)) (b x ![v 1]))
          (mul_eq_zero_of_left (h2 (v 1)) (b x ![v 0]))).trans
            ((sub_zero (0 : ℝ)).trans (mul_eq_zero_of_left (h2 (Y x)) _).symm)
    rw [Manifold.extDeriv_fun_smul (hFt t) hb]
    have h3 : F t x * D x v = -G (φ (-t) x) * D x v +
        (G (φ (-t) x) * D x v + F t x * D x v) := by ring
    exact h3.trans (congrArg (fun r => -G (φ (-t) x) * D x v + (r + F t x * D x v)) h1.symm)
  have hI : ∀ t, Manifold.integral (𝓡 2) o (fun x => (-G (φ (-t) x)) • D x) = I t := fun t => by
    have hs := Manifold.IsSmoothForm.fun_smul (hFt t) hb
    have h1 := Manifold.integral_add_of_continuousInCharts (𝓡 2) o (hGs t).continuousInCharts
      hs.extDeriv.continuousInCharts hk
    rw [Manifold.integral_extDeriv_eq_zero o hk hs, add_zero, ← hst] at h1
    exact h1.symm
  have hsub : ∀ a b, ∫ t in a..b, I t = I b - I a := fun a b => by
    have h1 := Manifold.intervalIntegral_integral_eq_sub o hk (β := fun t x => F t x • D x)
      (β' := fun t x => (-G (φ (-t) x)) • D x) a b (fun c t z hz v => by
        have h1 := (hfφ (-t) ((extChartAt (𝓡 2) c).symm z)).scomp t (hasDerivAt_neg t)
        rw [neg_one_smul] at h1
        exact h1.mul_const (Manifold.formInChartB (𝓡 2) c D z v)) (fun c v => by
        have h1 : Continuous fun p : ℝ × X => -G (φ (-p.1) p.2) :=
          (hG.continuous.comp (hφ.continuous.comp (continuous_fst.neg.prodMk continuous_snd))).neg
        have h2 := h1.comp_continuousOn (continuousOn_fst.prodMk
          ((continuousOn_extChartAt_symm c).comp continuousOn_snd fun p hp => hp.2) :
            ContinuousOn _ (univ ×ˢ (extChartAt (𝓡 2) c).target))
        have h3 : ContinuousOn (fun z => Manifold.formInChartB (𝓡 2) c D z v)
            (extChartAt (𝓡 2) c).target :=
          (continuous_eval_const v).comp_continuousOn (hDs c).continuousOn
        exact h2.mul (h3.comp continuousOn_snd fun p hp => hp.2))
        fun t => (hFs t).continuousInCharts
    rw [← h1]
    exact intervalIntegral.integral_congr fun t _ => (hI t).symm
  have hFD : ∀ t x, 0 ≤ Manifold.formDensity (𝓡 2) o (fun x => F t x • D x) hk
      (finBasis ℝ (EuclideanSpace ℝ (Fin 2))) x := fun t x => by
    rw [formDensity_fun_smul o (F t)]
    by_cases hx : x ∈ W
    · exact mul_nonneg (hf0 _) (hpos x (subset_closure hx)).le
    · exact (mul_eq_zero_of_left (hfz _ (hback t x hx)) _).ge
  have hI0 : ∀ t, 0 ≤ I t := fun t => integral_nonneg_of_formDensity_nonneg o hk (hFD t)
  have hpos0 : 0 < I 0 := by
    refine (hI0 0).lt_of_ne fun h1 => ?_
    obtain ⟨x, hx⟩ := hne
    have h2 := Manifold.eq_zero_of_formDensity_nonneg (I := 𝓡 2) o hk
      (hFs 0).continuousInCharts (hFD 0) h1.symm
    have h3 : 0 < F 0 x := by
      have h4 : φ (-0) x = x := by rw [neg_zero, h0]
      exact (hf0 _).lt_of_ne' (h4.symm ▸ (hfW ▸ hx : x ∈ support f))
    refine (mul_pos h3 (hpos x (subset_closure hx))).ne' ?_
    rw [← formDensity_fun_smul o (F 0), h2]
    exact smul_zero _
  obtain ⟨A, hA⟩ : ∃ A, ∀ t, I t ≤ A := by
    obtain ⟨θ, hθ, hθr, hθP, hθ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) (𝓡 2)
      (isOpen_setOf_formDensity_pos o hDs.continuousInCharts hk) (isClosed_closure (s := W)) hpos
    obtain ⟨C, hC⟩ := (isCompact_range hf.continuous).bddAbove
    have hC0 : 0 ≤ C := hne.elim fun x _ => (hf0 x).trans (hC (mem_range_self x))
    refine ⟨Manifold.integral (𝓡 2) o fun x => (C * θ x) • D x, fun t => ?_⟩
    have hs : Manifold.IsSmoothForm (𝓡 2) fun x => (C * θ x - F t x) • D x :=
      Manifold.IsSmoothForm.fun_smul ((contMDiff_const.mul hθ).sub (hFt t)) hDs
    have h1 := Manifold.integral_add_of_continuousInCharts (𝓡 2) o (hFs t).continuousInCharts
      hs.continuousInCharts hk
    have h2 : (fun x => F t x • D x + (C * θ x - F t x) • D x) = fun x => (C * θ x) • D x := by
      funext x
      rw [← add_smul, add_sub_cancel]
    rw [← h2, h1]
    refine le_add_of_nonneg_right (integral_nonneg_of_formDensity_nonneg o hk fun x => ?_)
    rw [formDensity_fun_smul o fun x => C * θ x - F t x]
    by_cases hx : x ∈ W
    · rw [(hθ1 x).1 (subset_closure hx), mul_one]
      exact mul_nonneg (sub_nonneg.2 (hC (mem_range_self _))) (hpos x (subset_closure hx)).le
    · rw [show F t x = 0 from hfz _ (hback t x hx), sub_zero]
      by_cases h3 : θ x = 0
      · rw [h3, mul_zero, zero_mul]
      · exact mul_nonneg (mul_nonneg hC0 (hθr (mem_range_self x)).1) (hθP.subset h3).le
  have hmono : Monotone I := fun a b hab => by
    have h1 : 0 ≤ ∫ t in a..b, I t := intervalIntegral.integral_nonneg hab fun t _ => hI0 t
    rw [hsub] at h1
    exact sub_nonneg.1 h1
  have hT : 0 ≤ A / I 0 := div_nonneg ((hI0 0).trans (hA 0)) hpos0.le
  have h1 : ∫ t in (0 : ℝ)..A / I 0, I 0 ≤ ∫ t in (0 : ℝ)..A / I 0, I t :=
    intervalIntegral.integral_mono_on hT (by simp) hmono.intervalIntegrable fun t ht => hmono ht.1
  rw [hsub, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    div_mul_cancel₀ _ hpos0.ne'] at h1
  exact (hA (A / I 0)).not_gt (h1.trans_lt (sub_lt_self _ hpos0))

end Region

section Tangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]

/-- **A flow slides the curves tangent to it along themselves.** -/
theorem eventually_mem_image_of_tangent {Y : (x : X) → TangentSpace 𝓘(ℝ, E) x}
    (hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x => (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, E) X)) {φ : ℝ → X → X}
    (hφ : ∀ (c : ℝ → X) (a b : ℝ), 0 ∈ Ioo a b → IsMIntegralCurveOn c Y (Ioo a b) →
      ∀ t ∈ Ioo a b, c t = φ t (c 0)) {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ) {u₀ : ℝ}
    (h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u₀ (1 : ℝ) ≠ 0)
    (ht : ∀ᶠ u in 𝓝 u₀, ∃ c : ℝ, Y (γ u) = c • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u (1 : ℝ))
    {N : Set ℝ} (hN : N ∈ 𝓝 u₀) : ∀ᶠ t in 𝓝 (0 : ℝ), φ t (γ u₀) ∈ γ '' N := by
  obtain ⟨α, hα⟩ : ∃ α : E →L[ℝ] ℝ, α (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u₀ (1 : ℝ)) = 1 :=
    SeparatingDual.exists_eq_one h0
  obtain ⟨l, hl⟩ := Manifold.exists_contMDiffMap_mfderiv_eq (γ u₀) α
  have hls : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ l := l.contMDiff
  set G : X → ℝ := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) l x (Y x)
  have hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G := fun x =>
    Manifold.contMDiffAt_mfderiv_apply (hls x) (hY x)
  set g : ℝ → ℝ := fun u => l (γ u)
  have hg : ContDiff ℝ ∞ g := (hls.comp hγ).contDiff
  have hgd : ∀ u, deriv g u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) l (γ u)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u (1 : ℝ)) := fun u => by
    have h1 := mfderiv_comp_apply u (hls.mdifferentiableAt (by simp) (x := γ u))
      (hγ.mdifferentiableAt (by simp)) (1 : ℝ)
    rw [mfderiv_eq_fderiv] at h1
    exact fderiv_apply_one_eq_deriv.symm.trans h1
  have hg0 : deriv g u₀ = 1 := (hgd u₀).trans ((DFunLike.congr_fun hl _).trans hα)
  have hg' : ContDiff ℝ ∞ (deriv g) := hg.deriv'
  set c : ℝ → ℝ := fun u => G (γ u) / deriv g u
  have hc : ContDiffAt ℝ 1 c u₀ := ((hG.comp hγ).contDiff.contDiffAt.of_le (by simp)).div
    (hg'.contDiffAt.of_le (by simp)) (hg0 ▸ one_ne_zero)
  obtain ⟨v, hv0, ε, hε, hv⟩ :=
    hc.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hvc : ContinuousAt v 0 := (hv 0 ⟨sub_neg.2 hε, add_pos_of_nonneg_of_pos (by norm_num)
      hε⟩).continuousAt
  have hne : ∀ᶠ u in 𝓝 u₀, deriv g u ≠ 0 :=
    hg'.continuous.continuousAt.eventually_ne (hg0 ▸ one_ne_zero)
  have hcY : ∀ᶠ u in 𝓝 u₀, Y (γ u) = c u • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u (1 : ℝ) := by
    filter_upwards [ht, hne] with u ⟨r, hr⟩ hu
    have h1 : G (γ u) = r * deriv g u := by
      rw [hgd]
      exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) l (γ u)) hr).trans (map_smul _ r _)
    rw [hr, show c u = r from (congrArg (· / deriv g u) h1).trans (mul_div_cancel_right₀ r hu)]
  obtain ⟨δ, hδ, hδv⟩ := Metric.eventually_nhds_iff_ball.1
    (hvc.eventually (hv0.symm ▸ (hcY.and hN) : ∀ᶠ u in 𝓝 (v 0), _))
  have hmin : 0 < min δ ε := lt_min hδ hε
  have hI : ∀ t ∈ Ioo (-min δ ε) (min δ ε), t ∈ Metric.ball (0 : ℝ) δ ∧
      HasDerivAt v (c (v t)) t := fun t ht => by
    have h1 : |t| < min δ ε := abs_lt.2 ht
    have h2 := abs_lt.1 (h1.trans_le (min_le_right δ ε))
    refine ⟨?_, hv t ⟨by linarith [h2.1], lt_add_of_nonneg_of_lt (by norm_num) h2.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact h1.trans_le (min_le_left δ ε)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hmin) hmin] with t ht
  refine ⟨v t, (hδv t (hI t ht).1).2, ?_⟩
  have h1 := hφ (fun t => γ (v t)) _ _ ⟨neg_lt_zero.2 hmin, hmin⟩ (fun s hs => ?_) t ht
  · rwa [hv0] at h1
  · refine (((hγ.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      (hI s hs).2.hasFDerivAt.hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext_ring ?_)).hasMFDerivWithinAt
    have h2 : ∀ (L : ℝ →L[ℝ] E) (r : ℝ) (w : E), w = r • L 1 → L ((1 : ℝ) • r) = (1 : ℝ) • w :=
      fun L r w hw => by rw [hw, ← map_smul, one_smul, one_smul, smul_eq_mul, mul_one]
    exact h2 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (v s)) _ _ (hδv s (hI s hs).1).1

end Tangent

end FurtherProofs.ContactClass
